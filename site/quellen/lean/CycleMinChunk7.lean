import Collatz.CycleMinDefs

/-! Satz 151, Block 7: Abstieg für alle Zahlen in `[458752, 524288)` (Kernel-Prüfung). -/

namespace Collatz

theorem dk7_0 : dscChk 458752 4096 = true := by decide +kernel
theorem dk7_1 : dscChk 462848 4096 = true := by decide +kernel
theorem dk7_2 : dscChk 466944 4096 = true := by decide +kernel
theorem dk7_3 : dscChk 471040 4096 = true := by decide +kernel
theorem dk7_4 : dscChk 475136 4096 = true := by decide +kernel
theorem dk7_5 : dscChk 479232 4096 = true := by decide +kernel
theorem dk7_6 : dscChk 483328 4096 = true := by decide +kernel
theorem dk7_7 : dscChk 487424 4096 = true := by decide +kernel
theorem dk7_8 : dscChk 491520 4096 = true := by decide +kernel
theorem dk7_9 : dscChk 495616 4096 = true := by decide +kernel
theorem dk7_10 : dscChk 499712 4096 = true := by decide +kernel
theorem dk7_11 : dscChk 503808 4096 = true := by decide +kernel
theorem dk7_12 : dscChk 507904 4096 = true := by decide +kernel
theorem dk7_13 : dscChk 512000 4096 = true := by decide +kernel
theorem dk7_14 : dscChk 516096 4096 = true := by decide +kernel
theorem dk7_15 : dscChk 520192 4096 = true := by decide +kernel

theorem dkc7_0 : dscChk 458752 4096 = true := dk7_0
theorem dkc7_1 : dscChk 458752 8192 = true :=
  dscChk_append (a := 458752) 4096 4096 dkc7_0 dk7_1
theorem dkc7_2 : dscChk 458752 12288 = true :=
  dscChk_append (a := 458752) 8192 4096 dkc7_1 dk7_2
theorem dkc7_3 : dscChk 458752 16384 = true :=
  dscChk_append (a := 458752) 12288 4096 dkc7_2 dk7_3
theorem dkc7_4 : dscChk 458752 20480 = true :=
  dscChk_append (a := 458752) 16384 4096 dkc7_3 dk7_4
theorem dkc7_5 : dscChk 458752 24576 = true :=
  dscChk_append (a := 458752) 20480 4096 dkc7_4 dk7_5
theorem dkc7_6 : dscChk 458752 28672 = true :=
  dscChk_append (a := 458752) 24576 4096 dkc7_5 dk7_6
theorem dkc7_7 : dscChk 458752 32768 = true :=
  dscChk_append (a := 458752) 28672 4096 dkc7_6 dk7_7
theorem dkc7_8 : dscChk 458752 36864 = true :=
  dscChk_append (a := 458752) 32768 4096 dkc7_7 dk7_8
theorem dkc7_9 : dscChk 458752 40960 = true :=
  dscChk_append (a := 458752) 36864 4096 dkc7_8 dk7_9
theorem dkc7_10 : dscChk 458752 45056 = true :=
  dscChk_append (a := 458752) 40960 4096 dkc7_9 dk7_10
theorem dkc7_11 : dscChk 458752 49152 = true :=
  dscChk_append (a := 458752) 45056 4096 dkc7_10 dk7_11
theorem dkc7_12 : dscChk 458752 53248 = true :=
  dscChk_append (a := 458752) 49152 4096 dkc7_11 dk7_12
theorem dkc7_13 : dscChk 458752 57344 = true :=
  dscChk_append (a := 458752) 53248 4096 dkc7_12 dk7_13
theorem dkc7_14 : dscChk 458752 61440 = true :=
  dscChk_append (a := 458752) 57344 4096 dkc7_13 dk7_14
theorem dkc7_15 : dscChk 458752 65536 = true :=
  dscChk_append (a := 458752) 61440 4096 dkc7_14 dk7_15

/-- Block 7 vollständig. -/
theorem dkBlock7 : dscChk 458752 65536 = true := dkc7_15

end Collatz
