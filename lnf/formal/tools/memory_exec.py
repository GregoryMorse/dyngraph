"""Run one Windows verification command under mandatory memory limits.

The Windows debugger creation event stops every descendant before its code
runs. A hard working-set quota is installed and read back at that event.
A Job Object also caps aggregate committed memory and live process count.
No command is continued if a limit cannot be enforced. Never run two copies
concurrently. Defaults leave ample headroom below the user's 2 GB ceiling.

API contracts:
https://learn.microsoft.com/en-us/windows/win32/api/memoryapi/nf-memoryapi-setprocessworkingsetsizeex
https://learn.microsoft.com/en-us/windows/win32/api/winnt/ns-winnt-jobobject_basic_limit_information
"""
import argparse
import ctypes as C
from ctypes import wintypes as W
import json
import os
from pathlib import Path
import subprocess
import sys

MAX_COMMIT = 1_250_000_000
MAX_WS = 350_000_000
MAX_PROCESSES = 4
WRAPPER_WS = 96_000_000

class BasicLimits(C.Structure):
    _fields_ = [('process_time', C.c_int64), ('job_time', C.c_int64), ('flags', W.DWORD),
                ('min_ws', C.c_size_t), ('max_ws', C.c_size_t), ('active', W.DWORD),
                ('affinity', C.c_size_t), ('priority', W.DWORD), ('scheduling', W.DWORD)]

class IOInfo(C.Structure):
    _fields_ = [(name, C.c_uint64) for name in ('read_ops', 'write_ops', 'other_ops', 'read_bytes', 'write_bytes', 'other_bytes')]

class ExtendedLimits(C.Structure):
    _fields_ = [('basic', BasicLimits), ('io', IOInfo), ('process_memory', C.c_size_t),
                ('job_memory', C.c_size_t), ('peak_process_memory', C.c_size_t), ('peak_job_memory', C.c_size_t)]

class Startup(C.Structure):
    _fields_ = [('cb', W.DWORD), ('reserved', W.LPWSTR), ('desktop', W.LPWSTR), ('title', W.LPWSTR),
                ('x', W.DWORD), ('y', W.DWORD), ('x_size', W.DWORD), ('y_size', W.DWORD),
                ('x_count', W.DWORD), ('y_count', W.DWORD), ('fill', W.DWORD), ('flags', W.DWORD),
                ('show', W.WORD), ('reserved_size', W.WORD), ('reserved_ptr', C.c_void_p),
                ('stdin', W.HANDLE), ('stdout', W.HANDLE), ('stderr', W.HANDLE)]

class ProcessInfo(C.Structure):
    _fields_ = [('process', W.HANDLE), ('thread', W.HANDLE), ('pid', W.DWORD), ('tid', W.DWORD)]

class ExceptionRecord(C.Structure):
    _fields_ = [('code', W.DWORD), ('flags', W.DWORD), ('nested', C.c_void_p), ('address', C.c_void_p),
                ('count', W.DWORD), ('parameters', C.c_size_t * 15)]

class ExceptionInfo(C.Structure):
    _fields_ = [('record', ExceptionRecord), ('first_chance', W.DWORD)]

class CreateProcessInfo(C.Structure):
    _fields_ = [('file', W.HANDLE), ('process', W.HANDLE), ('thread', W.HANDLE), ('base', C.c_void_p),
                ('debug_offset', W.DWORD), ('debug_size', W.DWORD), ('tls', C.c_void_p),
                ('start', C.c_void_p), ('image', C.c_void_p), ('unicode', W.WORD)]

class CreateThreadInfo(C.Structure):
    _fields_ = [('thread', W.HANDLE), ('tls', C.c_void_p), ('start', C.c_void_p)]

class LoadDllInfo(C.Structure):
    _fields_ = [('file', W.HANDLE), ('base', C.c_void_p), ('debug_offset', W.DWORD),
                ('debug_size', W.DWORD), ('image', C.c_void_p), ('unicode', W.WORD)]

class DebugUnion(C.Union):
    _fields_ = [('exception', ExceptionInfo), ('create', CreateProcessInfo),
                ('create_thread', CreateThreadInfo), ('exit_code', W.DWORD), ('dll', LoadDllInfo)]

class DebugEvent(C.Structure):
    _fields_ = [('code', W.DWORD), ('pid', W.DWORD), ('tid', W.DWORD), ('data', DebugUnion)]

class MemoryInfo(C.Structure):
    _fields_ = [('cb', W.DWORD), ('page_faults', W.DWORD)] + [(name, C.c_size_t) for name in
        ('peak_ws', 'ws', 'peak_paged', 'paged', 'peak_nonpaged', 'nonpaged', 'pagefile', 'peak_pagefile', 'private')]

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--stats', type=Path)
    parser.add_argument('--commit-mb', type=int, default=1250)
    parser.add_argument('--working-set-mb', type=int, default=350)
    parser.add_argument('command', nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command[1:] if args.command[:1] == ['--'] else args.command
    if os.name != 'nt' or C.sizeof(C.c_void_p) != 8:
        parser.error('This runner requires 64-bit Windows; no uncapped fallback is allowed.')
    if not command or not (16 <= args.commit_mb <= 1250) or not (16 <= args.working_set_mb <= 350):
        parser.error('Supply a command; limits may only be lowered, never raised.')
    if Path(command[0]).name.casefold() in ('python', 'python.exe'):
        command[0] = sys.executable
    commit_limit = args.commit_mb * 1_000_000
    ws_limit = args.working_set_mb * 1_000_000
    assert commit_limit <= MAX_COMMIT and MAX_PROCESSES * ws_limit + WRAPPER_WS < 2_000_000_000
    k = C.WinDLL('kernel32', use_last_error=True)
    p = C.WinDLL('psapi', use_last_error=True)
    def bind(lib, name, restype, types):
        fn = getattr(lib, name); fn.restype = restype; fn.argtypes = types; return fn
    create_job = bind(k, 'CreateJobObjectW', W.HANDLE, [C.c_void_p, W.LPCWSTR])
    set_job = bind(k, 'SetInformationJobObject', W.BOOL, [W.HANDLE, C.c_int, C.c_void_p, W.DWORD])
    query_job = bind(k, 'QueryInformationJobObject', W.BOOL, [W.HANDLE, C.c_int, C.c_void_p, W.DWORD, C.c_void_p])
    assign_job = bind(k, 'AssignProcessToJobObject', W.BOOL, [W.HANDLE, W.HANDLE])
    in_job = bind(k, 'IsProcessInJob', W.BOOL, [W.HANDLE, W.HANDLE, C.POINTER(W.BOOL)])
    terminate_job = bind(k, 'TerminateJobObject', W.BOOL, [W.HANDLE, W.UINT])
    terminate_process = bind(k, 'TerminateProcess', W.BOOL, [W.HANDLE, W.UINT])
    close = bind(k, 'CloseHandle', W.BOOL, [W.HANDLE])
    current = bind(k, 'GetCurrentProcess', W.HANDLE, [])
    create_mutex = bind(k, 'CreateMutexW', W.HANDLE, [C.c_void_p, W.BOOL, W.LPCWSTR])
    wait_mutex = bind(k, 'WaitForSingleObject', W.DWORD, [W.HANDLE, W.DWORD])
    release_mutex = bind(k, 'ReleaseMutex', W.BOOL, [W.HANDLE])
    image_name = bind(k, 'QueryFullProcessImageNameW', W.BOOL, [W.HANDLE, W.DWORD, W.LPWSTR, C.POINTER(W.DWORD)])
    set_ws = bind(k, 'SetProcessWorkingSetSizeEx', W.BOOL, [W.HANDLE, C.c_size_t, C.c_size_t, W.DWORD])
    get_ws = bind(k, 'GetProcessWorkingSetSizeEx', W.BOOL,
                  [W.HANDLE, C.POINTER(C.c_size_t), C.POINTER(C.c_size_t), C.POINTER(W.DWORD)])
    std_handle = bind(k, 'GetStdHandle', W.HANDLE, [W.DWORD])
    inherit = bind(k, 'SetHandleInformation', W.BOOL, [W.HANDLE, W.DWORD, W.DWORD])
    create = bind(k, 'CreateProcessW', W.BOOL, [W.LPCWSTR, W.LPWSTR, C.c_void_p, C.c_void_p, W.BOOL,
                    W.DWORD, C.c_void_p, W.LPCWSTR, C.POINTER(Startup), C.POINTER(ProcessInfo)])
    open_process = bind(k, 'OpenProcess', W.HANDLE, [W.DWORD, W.BOOL, W.DWORD])
    wait = bind(k, 'WaitForDebugEvent', W.BOOL, [C.POINTER(DebugEvent), W.DWORD])
    proceed = bind(k, 'ContinueDebugEvent', W.BOOL, [W.DWORD, W.DWORD, W.DWORD])
    memory = bind(p, 'GetProcessMemoryInfo', W.BOOL, [W.HANDLE, C.POINTER(MemoryInfo), W.DWORD])
    def require(ok, operation):
        if not ok:
            raise OSError(C.get_last_error(), operation)
    def hard_ws(handle, limit):
        require(set_ws(handle, 1_048_576, limit, 0x4), 'set hard working-set maximum')
        lo, hi, flags = C.c_size_t(), C.c_size_t(), W.DWORD()
        require(get_ws(handle, C.byref(lo), C.byref(hi), C.byref(flags)), 'read back working-set limit')
        if not (flags.value & 0x4) or hi.value > limit:
            raise RuntimeError('Hard working-set limit was not verified; refusing execution.')
        return hi.value
    class Luid(C.Structure):
        _fields_ = [('low', W.DWORD), ('high', W.LONG)]
    class Privilege(C.Structure):
        _fields_ = [('luid', Luid), ('attributes', W.DWORD)]
    class TokenPrivileges(C.Structure):
        _fields_ = [('count', W.DWORD), ('entry', Privilege)]
    adv = C.WinDLL('advapi32', use_last_error=True)
    open_token = bind(adv, 'OpenProcessToken', W.BOOL, [W.HANDLE, W.DWORD, C.POINTER(W.HANDLE)])
    lookup = bind(adv, 'LookupPrivilegeValueW', W.BOOL, [W.LPCWSTR, W.LPCWSTR, C.POINTER(Luid)])
    adjust = bind(adv, 'AdjustTokenPrivileges', W.BOOL,
                  [W.HANDLE, W.BOOL, C.POINTER(TokenPrivileges), W.DWORD, C.c_void_p, C.c_void_p])
    token = W.HANDLE()
    require(open_token(current(), 0x28, C.byref(token)), 'open own quota-privilege token')
    try:
        privileges = TokenPrivileges(); privileges.count = 1; privileges.entry.attributes = 2
        require(lookup(None, 'SeIncreaseWorkingSetPrivilege', C.byref(privileges.entry.luid)), 'lookup working-set privilege')
        C.set_last_error(0)
        require(adjust(token, False, C.byref(privileges), 0, None, None), 'enable own working-set privilege')
        if C.get_last_error():
            raise OSError(C.get_last_error(), 'working-set privilege unavailable; refusing uncapped execution')
    finally:
        close(token)
    hard_ws(current(), WRAPPER_WS)
    budget_mutex = create_mutex(None, False, 'Local\\CodexLeanMemoryBudgetV1')
    require(budget_mutex, 'create shared verification memory-budget mutex')
    while True:
        status = wait_mutex(budget_mutex, 1000)
        if status in (0, 0x80): break
        if status != 258: raise OSError(C.get_last_error(), 'wait for shared memory budget')
    assert C.sizeof(DebugEvent) == 176 and C.sizeof(ExtendedLimits) == 144
    job = create_job(None, None)
    require(job, 'create verification job')
    info = ProcessInfo()
    active = {}
    stats = {'commit_limit_bytes': commit_limit, 'per_process_hard_working_set_bytes': ws_limit,
             'maximum_child_processes': MAX_PROCESSES, 'wrapper_hard_working_set_bytes': WRAPPER_WS,
             'aggregate_resident_budget_bytes': MAX_PROCESSES * ws_limit + WRAPPER_WS,
             'hard_limits_verified_before_every_process_continuation': True,
             'peak_job_committed_bytes': 0, 'peak_observed_sum_working_set_bytes': 0,
             'peak_individual_working_set_bytes': 0, 'processes_capped': 0, 'executables_seen': {},
             'shared_memory_budget_mutex_held': True, 'raw_exit_code': None}
    root_exit = None
    try:
        limits = ExtendedLimits()
        limits.basic.flags = 0x100 | 0x200 | 0x8 | 0x2000  # process/job memory, active count, kill on close
        limits.basic.active = MAX_PROCESSES
        limits.process_memory = commit_limit
        limits.job_memory = commit_limit
        require(set_job(job, 9, C.byref(limits), C.sizeof(limits)), 'set aggregate job memory limits')
        os.environ['LEAN_NUM_THREADS'] = '1'
        # Reduce idle allocator commitment; the independent Windows quotas
        # remain mandatory even if the invoked executable ignores these.
        os.environ['MIMALLOC_ARENA_EAGER_COMMIT'] = '0'
        os.environ['MIMALLOC_PURGE_DELAY'] = '0'
        startup = Startup(); startup.cb = C.sizeof(startup); startup.flags = 0x101; startup.show = 0
        for field, number in [('stdin', -10), ('stdout', -11), ('stderr', -12)]:
            handle = std_handle(number & 0xffffffff)
            setattr(startup, field, handle)
            if handle and handle != C.c_void_p(-1).value:
                require(inherit(handle, 1, 1), 'inherit standard I/O handle')
        require(create(None, C.create_unicode_buffer(subprocess.list2cmdline(command)), None, None, True,
                       0x1 | 0x08000000, None, os.getcwd(), C.byref(startup), C.byref(info)),
                'launch command with descendant debugger events')
        require(assign_job(job, info.process), 'assign stopped root process to memory job')
        while root_exit is None or active:
            event = DebugEvent()
            if not wait(C.byref(event), 100):
                error = C.get_last_error()
                if error != 121:
                    raise OSError(error, 'wait for protected verification process')
            else:
                continuation = 0x00010002  # DBG_CONTINUE
                if event.code == 3:  # CREATE_PROCESS: every initial thread is stopped here
                    handle = open_process(0x1511, False, event.pid)
                    require(handle, 'open own stopped child quota handle')
                    belongs = W.BOOL()
                    require(in_job(handle, job, C.byref(belongs)), 'query child job membership')
                    if not belongs.value:
                        require(assign_job(job, handle), 'assign child to aggregate memory job')
                    hard_ws(handle, ws_limit)
                    active[event.pid] = handle
                    stats['processes_capped'] += 1
                    path_buffer = C.create_unicode_buffer(32768); path_length = W.DWORD(len(path_buffer))
                    if image_name(handle, 0, path_buffer, C.byref(path_length)):
                        executable = Path(path_buffer.value).name
                        stats['executables_seen'][executable] = stats['executables_seen'].get(executable, 0) + 1
                    if event.data.create.file:
                        close(event.data.create.file)
                elif event.code == 5:  # EXIT_PROCESS
                    if event.pid == info.pid:
                        root_exit = event.data.exit_code
                    finished_handle = active.pop(event.pid, None)
                    if finished_handle: close(finished_handle)
                elif event.code == 6 and event.data.dll.file:
                    close(event.data.dll.file)
                elif event.code == 1 and event.data.exception.record.code not in (0x80000003, 0x80000004):
                    continuation = 0x80010001  # preserve ordinary exception handling
                require(proceed(event.pid, event.tid, continuation), 'continue protected process')
            total_ws = 0
            for handle in active.values():
                counters = MemoryInfo(); counters.cb = C.sizeof(counters)
                if memory(handle, C.byref(counters), C.sizeof(counters)):
                    total_ws += counters.ws
                    stats['peak_individual_working_set_bytes'] = max(stats['peak_individual_working_set_bytes'], counters.peak_ws)
            stats['peak_observed_sum_working_set_bytes'] = max(stats['peak_observed_sum_working_set_bytes'], total_ws)
            observed = ExtendedLimits()
            require(query_job(job, 9, C.byref(observed), C.sizeof(observed), None), 'query protected job memory')
            stats['peak_job_committed_bytes'] = max(stats['peak_job_committed_bytes'], observed.peak_job_memory)
        stats['raw_exit_code'] = root_exit
    except BaseException as error:
        stats['hard_limits_verified_before_every_process_continuation'] = False
        stats['error'] = str(error)
        terminate_job(job, 3)
        if info.process:
            terminate_process(info.process, 3)
        raise
    finally:
        if args.stats:
            args.stats.write_text(json.dumps(stats, indent=2) + '\n', encoding='utf-8')
        print('memory limits: ' + json.dumps(stats), flush=True)
        if info.thread: close(info.thread)
        if info.process: close(info.process)
        close(job)
        release_mutex(budget_mutex)
        close(budget_mutex)
    return 0 if root_exit == 0 else 1

if __name__ == '__main__':
    raise SystemExit(main())
