import Collatz.CycleMinDefs

/-! Satz 151, Block 1: Abstieg für alle Zahlen in `[65536, 131072)` (Kernel-Prüfung). -/

namespace Collatz

theorem dk1_0 : dscChk 65536 4096 = true := by decide +kernel
theorem dk1_1 : dscChk 69632 4096 = true := by decide +kernel
theorem dk1_2 : dscChk 73728 4096 = true := by decide +kernel
theorem dk1_3 : dscChk 77824 4096 = true := by decide +kernel
theorem dk1_4 : dscChk 81920 4096 = true := by decide +kernel
theorem dk1_5 : dscChk 86016 4096 = true := by decide +kernel
theorem dk1_6 : dscChk 90112 4096 = true := by decide +kernel
theorem dk1_7 : dscChk 94208 4096 = true := by decide +kernel
theorem dk1_8 : dscChk 98304 4096 = true := by decide +kernel
theorem dk1_9 : dscChk 102400 4096 = true := by decide +kernel
theorem dk1_10 : dscChk 106496 4096 = true := by decide +kernel
theorem dk1_11 : dscChk 110592 4096 = true := by decide +kernel
theorem dk1_12 : dscChk 114688 4096 = true := by decide +kernel
theorem dk1_13 : dscChk 118784 4096 = true := by decide +kernel
theorem dk1_14 : dscChk 122880 4096 = true := by decide +kernel
theorem dk1_15 : dscChk 126976 4096 = true := by decide +kernel

theorem dkc1_0 : dscChk 65536 4096 = true := dk1_0
theorem dkc1_1 : dscChk 65536 8192 = true :=
  dscChk_append (a := 65536) 4096 4096 dkc1_0 dk1_1
theorem dkc1_2 : dscChk 65536 12288 = true :=
  dscChk_append (a := 65536) 8192 4096 dkc1_1 dk1_2
theorem dkc1_3 : dscChk 65536 16384 = true :=
  dscChk_append (a := 65536) 12288 4096 dkc1_2 dk1_3
theorem dkc1_4 : dscChk 65536 20480 = true :=
  dscChk_append (a := 65536) 16384 4096 dkc1_3 dk1_4
theorem dkc1_5 : dscChk 65536 24576 = true :=
  dscChk_append (a := 65536) 20480 4096 dkc1_4 dk1_5
theorem dkc1_6 : dscChk 65536 28672 = true :=
  dscChk_append (a := 65536) 24576 4096 dkc1_5 dk1_6
theorem dkc1_7 : dscChk 65536 32768 = true :=
  dscChk_append (a := 65536) 28672 4096 dkc1_6 dk1_7
theorem dkc1_8 : dscChk 65536 36864 = true :=
  dscChk_append (a := 65536) 32768 4096 dkc1_7 dk1_8
theorem dkc1_9 : dscChk 65536 40960 = true :=
  dscChk_append (a := 65536) 36864 4096 dkc1_8 dk1_9
theorem dkc1_10 : dscChk 65536 45056 = true :=
  dscChk_append (a := 65536) 40960 4096 dkc1_9 dk1_10
theorem dkc1_11 : dscChk 65536 49152 = true :=
  dscChk_append (a := 65536) 45056 4096 dkc1_10 dk1_11
theorem dkc1_12 : dscChk 65536 53248 = true :=
  dscChk_append (a := 65536) 49152 4096 dkc1_11 dk1_12
theorem dkc1_13 : dscChk 65536 57344 = true :=
  dscChk_append (a := 65536) 53248 4096 dkc1_12 dk1_13
theorem dkc1_14 : dscChk 65536 61440 = true :=
  dscChk_append (a := 65536) 57344 4096 dkc1_13 dk1_14
theorem dkc1_15 : dscChk 65536 65536 = true :=
  dscChk_append (a := 65536) 61440 4096 dkc1_14 dk1_15

/-- Block 1 vollständig. -/
theorem dkBlock1 : dscChk 65536 65536 = true := dkc1_15

end Collatz
