#https://hg.python.org/cpython/file/tip/Tools/parser/unparse.py
#designed to handle basic function recursion, static class function, and instance class function recursion
#will not handle dynamic code scenarios or perhaps other non-standard variants
#does not handle corecursion unless from nested function, it could be solved by building a call graph
#CWE-674: Uncontrolled Recursion https://cwe.mitre.org/data/definitions/674.html
#usage: python findpyrecursive.py [dirname] [--no-gui]
#  scans dirname (default ".") RECURSIVELY for *.py and reports recursion;
#  progress is shown in an async popup (progress bar weighted by bytes,
#  current file, counts, cancel button) or, with --no-gui or when tkinter
#  is unavailable, as a single-line console progress bar
def dispatch(fname, tree, classname=None, report=print):
  import ast
  for t in ast.walk(tree):
    if isinstance(t, ast.ClassDef):
      for b in t.body: dispatch(fname, b, t.name, report)
    elif isinstance(t, (ast.FunctionDef, ast.AsyncFunctionDef)):
      for item in ast.walk(t):
        if isinstance(item, ast.Call):
          if isinstance(item.func, ast.Name):
            if item.func.id == t.name:
              report("Recursion detected: " + fname + " " + t.name)
              break
          elif isinstance(item.func, ast.Attribute) and not classname is None:
            if isinstance(item.func.value, ast.Name):
              if item.func.value.id == classname:
                if item.func.attr == t.name:
                  report("Class Static Recursion detected: " + fname + " " + classname + " " + item.func.attr)
                  break
              elif item.func.value.id == "self":
                if item.func.attr == t.name:
                  report("Class Recursion detected: " + fname + " " + classname + " " + item.func.attr)
                  break

def check_file(filename, report=print):
  import tokenize
  import ast
  import warnings
  with open(filename, "rb") as pyfile:
    encoding = tokenize.detect_encoding(pyfile.readline)[0]
  with open(filename, "r", encoding=encoding) as pyfile:
    source = pyfile.read()
  with warnings.catch_warnings():
    warnings.simplefilter("ignore")              #warnings belong to the
    tree = compile(source, filename, "exec", ast.PyCF_ONLY_AST)  #scanned file
  dispatch(filename, tree, None, report)

def enum_py_dir(dirname, on_progress=None):
  #recursive scandir walk collecting (path, size); cheap stat comes free
  #with the directory entry, so the total byte count costs nothing extra.
  #on_progress(count) is called periodically so the UI can show that the
  #enumeration phase itself is alive on huge trees.
  import os
  out = []
  stack = [dirname]
  while stack:
    d = stack.pop()
    try:
      with os.scandir(d) as it:
        for entry in it:
          try:
            if entry.is_dir(follow_symlinks=False):
              stack.append(entry.path)
            elif entry.name.endswith(".py") and entry.is_file(follow_symlinks=False):
              out.append((entry.path, entry.stat(follow_symlinks=False).st_size))
              if on_progress and len(out) % 64 == 0: on_progress(len(out))
          except OSError:
            pass                                 #unreadable entry: skip
    except OSError:
      pass                                       #unreadable dir: skip
  return out

class ScanState(object):
  #shared worker -> UI state; plain attribute writes are atomic enough for
  #a progress display, no lock needed
  def __init__(self):
    self.phase = "enumerating"
    self.enum_count = 0
    self.total_files = 0
    self.total_bytes = 0
    self.done_files = 0
    self.done_bytes = 0
    self.current = ""
    self.hits = 0
    self.errors = 0
    self.cancelled = False
    self.finished = False

def scan_worker(dirname, state, report):
  files = enum_py_dir(dirname, lambda c: setattr(state, "enum_count", c))
  state.total_files = len(files)
  state.total_bytes = sum(sz for _, sz in files) or 1
  state.phase = "scanning"
  for path, sz in files:
    if state.cancelled: break
    state.current = path
    try:
      check_file(path, report)
    except Exception:
      state.errors += 1                          #broken/undecodable file: skip
    state.done_files += 1
    state.done_bytes += sz
  state.finished = True

def run_gui(dirname, state, report):
  import tkinter as tk
  from tkinter import ttk
  root = tk.Tk()
  root.title("findpyrecursive: " + dirname)
  root.minsize(560, 0)
  frm = ttk.Frame(root, padding=12)
  frm.pack(fill="both", expand=True)
  status = ttk.Label(frm, text="Enumerating files...", anchor="w")
  status.pack(fill="x")
  bar = ttk.Progressbar(frm, maximum=1.0, value=0.0, mode="determinate")
  bar.pack(fill="x", pady=6)
  cur = ttk.Label(frm, text="", anchor="w")
  cur.pack(fill="x")
  ttk.Button(frm, text="Cancel",
             command=lambda: setattr(state, "cancelled", True)).pack(anchor="e", pady=(8, 0))
  root.protocol("WM_DELETE_WINDOW", lambda: setattr(state, "cancelled", True))
  def elide(p, n=72):
    return p if len(p) <= n else p[:n // 2 - 2] + "..." + p[-(n - n // 2 - 1):]
  def mb(b): return "%.1f MB" % (b / 1048576.0)
  def tick():
    if state.phase == "enumerating":
      status.config(text="Enumerating files... %d found" % state.enum_count)
      bar.config(mode="indeterminate")
      bar.step(3)
    else:
      bar.config(mode="determinate")
      bar["value"] = state.done_bytes / state.total_bytes
      status.config(text="%d / %d files   %s / %s   %d recursion(s), %d skipped"
                    % (state.done_files, state.total_files,
                       mb(state.done_bytes), mb(state.total_bytes),
                       state.hits, state.errors))
      cur.config(text=elide(state.current))
    if state.finished or state.cancelled:
      root.destroy()
    else:
      root.after(100, tick)
  root.after(100, tick)
  root.mainloop()

def run_console(state):
  import sys, time
  while not (state.finished or state.cancelled):
    if state.phase == "enumerating":
      sys.stderr.write("\rEnumerating files... %d found" % state.enum_count)
    else:
      frac = state.done_bytes / state.total_bytes
      n = int(frac * 40)
      sys.stderr.write("\r[%s%s] %3d%%  %d/%d  %s"
                       % ("#" * n, "-" * (40 - n), int(frac * 100),
                          state.done_files, state.total_files,
                          state.current[-48:].ljust(48)))
    sys.stderr.flush()
    time.sleep(0.1)
  sys.stderr.write("\n")

def main():
  import sys, threading
  args = [a for a in sys.argv[1:] if a != "--no-gui"]
  dirname = args[0] if args else "."
  state = ScanState()
  console = "--no-gui" in sys.argv[1:]
  def report(msg):
    state.hits += 1
    if console:
      sys.stderr.write("\r" + " " * 110 + "\r")  #clear the progress line
    print(msg)
  worker = threading.Thread(target=scan_worker, args=(dirname, state, report), daemon=True)
  worker.start()
  gui = "--no-gui" not in sys.argv[1:]
  if gui:
    try:
      run_gui(dirname, state, report)
    except Exception:
      gui = False                                #no display / no tkinter
  if not gui:
    run_console(state)
  worker.join(timeout=1.0 if state.cancelled else None)
  print("%s: %d file(s), %d recursion report(s), %d file(s) skipped%s"
        % (dirname, state.done_files, state.hits, state.errors,
           " [cancelled]" if state.cancelled else ""))

if __name__ == "__main__":
  main()
