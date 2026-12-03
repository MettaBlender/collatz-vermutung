import Collatz.CycleMinDefs

/-! Satz 151, Block 0: Abstieg für alle Zahlen in `[0, 65536)` (Kernel-Prüfung). -/

namespace Collatz

theorem dk0_0 : dscChk 0 4096 = true := by decide +kernel
theorem dk0_1 : dscChk 4096 4096 = true := by decide +kernel
theorem dk0_2 : dscChk 8192 4096 = true := by decide +kernel
theorem dk0_3 : dscChk 12288 4096 = true := by decide +kernel
theorem dk0_4 : dscChk 16384 4096 = true := by decide +kernel
theorem dk0_5 : dscChk 20480 4096 = true := by decide +kernel
theorem dk0_6 : dscChk 24576 4096 = true := by decide +kernel
theorem dk0_7 : dscChk 28672 4096 = true := by decide +kernel
theorem dk0_8 : dscChk 32768 4096 = true := by decide +kernel
theorem dk0_9 : dscChk 36864 4096 = true := by decide +kernel
theorem dk0_10 : dscChk 40960 4096 = true := by decide +kernel
theorem dk0_11 : dscChk 45056 4096 = true := by decide +kernel
theorem dk0_12 : dscChk 49152 4096 = true := by decide +kernel
theorem dk0_13 : dscChk 53248 4096 = true := by decide +kernel
theorem dk0_14 : dscChk 57344 4096 = true := by decide +kernel
theorem dk0_15 : dscChk 61440 4096 = true := by decide +kernel

theorem dkc0_0 : dscChk 0 4096 = true := dk0_0
theorem dkc0_1 : dscChk 0 8192 = true :=
  dscChk_append (a := 0) 4096 4096 dkc0_0 dk0_1
theorem dkc0_2 : dscChk 0 12288 = true :=
  dscChk_append (a := 0) 8192 4096 dkc0_1 dk0_2
theorem dkc0_3 : dscChk 0 16384 = true :=
  dscChk_append (a := 0) 12288 4096 dkc0_2 dk0_3
theorem dkc0_4 : dscChk 0 20480 = true :=
  dscChk_append (a := 0) 16384 4096 dkc0_3 dk0_4
theorem dkc0_5 : dscChk 0 24576 = true :=
  dscChk_append (a := 0) 20480 4096 dkc0_4 dk0_5
theorem dkc0_6 : dscChk 0 28672 = true :=
  dscChk_append (a := 0) 24576 4096 dkc0_5 dk0_6
theorem dkc0_7 : dscChk 0 32768 = true :=
  dscChk_append (a := 0) 28672 4096 dkc0_6 dk0_7
theorem dkc0_8 : dscChk 0 36864 = true :=
  dscChk_append (a := 0) 32768 4096 dkc0_7 dk0_8
theorem dkc0_9 : dscChk 0 40960 = true :=
  dscChk_append (a := 0) 36864 4096 dkc0_8 dk0_9
theorem dkc0_10 : dscChk 0 45056 = true :=
  dscChk_append (a := 0) 40960 4096 dkc0_9 dk0_10
theorem dkc0_11 : dscChk 0 49152 = true :=
  dscChk_append (a := 0) 45056 4096 dkc0_10 dk0_11
theorem dkc0_12 : dscChk 0 53248 = true :=
  dscChk_append (a := 0) 49152 4096 dkc0_11 dk0_12
theorem dkc0_13 : dscChk 0 57344 = true :=
  dscChk_append (a := 0) 53248 4096 dkc0_12 dk0_13
theorem dkc0_14 : dscChk 0 61440 = true :=
  dscChk_append (a := 0) 57344 4096 dkc0_13 dk0_14
theorem dkc0_15 : dscChk 0 65536 = true :=
  dscChk_append (a := 0) 61440 4096 dkc0_14 dk0_15

/-- Block 0 vollständig. -/
theorem dkBlock0 : dscChk 0 65536 = true := dkc0_15

end Collatz
