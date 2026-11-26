"""Require the repository's Windows process-tree quota before invoking Lean.

Launch verification once through lnf/formal/tools/memory_exec.py. The check
uses the actual inherited Job Object and working-set quota, not an environment
variable that could accidentally advertise an unenforced limit.
"""
import ctypes as C
from ctypes import wintypes as W
import os

LEAN_FLAGS = ['--memory=2048', '-j1']


class BasicLimits(C.Structure):
    _fields_ = [('process_time', C.c_int64), ('job_time', C.c_int64),
                ('flags', W.DWORD), ('min_ws', C.c_size_t), ('max_ws', C.c_size_t),
                ('active', W.DWORD), ('affinity', C.c_size_t),
                ('priority', W.DWORD), ('scheduling', W.DWORD)]


class IOInfo(C.Structure):
    _fields_ = [(name, C.c_uint64) for name in
                ('read_ops', 'write_ops', 'other_ops', 'read_bytes', 'write_bytes', 'other_bytes')]


class ExtendedLimits(C.Structure):
    _fields_ = [('basic', BasicLimits), ('io', IOInfo),
                ('process_memory', C.c_size_t), ('job_memory', C.c_size_t),
                ('peak_process_memory', C.c_size_t), ('peak_job_memory', C.c_size_t)]


def require_memory_budget(*, history=True):
    """Fail closed unless the mandatory process-tree limits are installed."""
    instructions = ('Run once through python lnf/formal/tools/memory_exec.py '
                    '--stats <memory.json> -- <verification command>.')
    if os.name != 'nt' or C.sizeof(C.c_void_p) != 8:
        raise RuntimeError('The mandatory quota runner requires 64-bit Windows. ' + instructions)
    kernel = C.WinDLL('kernel32', use_last_error=True)
    query = kernel.QueryInformationJobObject
    query.restype = W.BOOL
    query.argtypes = [W.HANDLE, C.c_int, C.c_void_p, W.DWORD, C.c_void_p]
    info = ExtendedLimits()
    if not query(None, 9, C.byref(info), C.sizeof(info), None):
        raise RuntimeError('No readable inherited verification Job Object. ' + instructions)
    current = kernel.GetCurrentProcess
    current.restype = W.HANDLE
    current.argtypes = []
    working_set = kernel.GetProcessWorkingSetSizeEx
    working_set.restype = W.BOOL
    working_set.argtypes = [W.HANDLE, C.POINTER(C.c_size_t), C.POINTER(C.c_size_t), C.POINTER(W.DWORD)]
    lo, hi, flags = C.c_size_t(), C.c_size_t(), W.DWORD()
    if not working_set(current(), C.byref(lo), C.byref(hi), C.byref(flags)):
        raise RuntimeError('Cannot read the inherited hard working-set quota. ' + instructions)
    valid = ((info.basic.flags & 0x308) == 0x308
             and 0 < info.job_memory <= 1_250_000_000
             and 0 < info.process_memory <= 1_250_000_000
             and 0 < info.basic.active <= 4
             and (flags.value & 0x4) != 0 and 0 < hi.value <= 350_000_000)
    if not valid:
        raise RuntimeError('Mandatory aggregate memory/child/working-set limits are absent. ' + instructions)
    if history:
        from evidence_storage import activate_history
        activate_history()
    return dict(aggregate_committed_limit_bytes=info.job_memory,
                per_process_committed_limit_bytes=info.process_memory,
                maximum_child_processes=info.basic.active,
                current_process_hard_working_set_bytes=hi.value,
                lean_memory_option_megabytes=2048,
                lean_threads=1,
                actual_inherited_limits_verified=True)


def lean_command(executable, *arguments):
    return [str(executable), *LEAN_FLAGS, *arguments]
