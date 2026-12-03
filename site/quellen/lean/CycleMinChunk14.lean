import Collatz.CycleMinDefs

/-! Satz 151, Block 14: Abstieg für alle Zahlen in `[917504, 983040)` (Kernel-Prüfung). -/

namespace Collatz

theorem dk14_0 : dscChk 917504 4096 = true := by decide +kernel
theorem dk14_1 : dscChk 921600 4096 = true := by decide +kernel
theorem dk14_2 : dscChk 925696 4096 = true := by decide +kernel
theorem dk14_3 : dscChk 929792 4096 = true := by decide +kernel
theorem dk14_4 : dscChk 933888 4096 = true := by decide +kernel
theorem dk14_5 : dscChk 937984 4096 = true := by decide +kernel
theorem dk14_6 : dscChk 942080 4096 = true := by decide +kernel
theorem dk14_7 : dscChk 946176 4096 = true := by decide +kernel
theorem dk14_8 : dscChk 950272 4096 = true := by decide +kernel
theorem dk14_9 : dscChk 954368 4096 = true := by decide +kernel
theorem dk14_10 : dscChk 958464 4096 = true := by decide +kernel
theorem dk14_11 : dscChk 962560 4096 = true := by decide +kernel
theorem dk14_12 : dscChk 966656 4096 = true := by decide +kernel
theorem dk14_13 : dscChk 970752 4096 = true := by decide +kernel
theorem dk14_14 : dscChk 974848 4096 = true := by decide +kernel
theorem dk14_15 : dscChk 978944 4096 = true := by decide +kernel

theorem dkc14_0 : dscChk 917504 4096 = true := dk14_0
theorem dkc14_1 : dscChk 917504 8192 = true :=
  dscChk_append (a := 917504) 4096 4096 dkc14_0 dk14_1
theorem dkc14_2 : dscChk 917504 12288 = true :=
  dscChk_append (a := 917504) 8192 4096 dkc14_1 dk14_2
theorem dkc14_3 : dscChk 917504 16384 = true :=
  dscChk_append (a := 917504) 12288 4096 dkc14_2 dk14_3
theorem dkc14_4 : dscChk 917504 20480 = true :=
  dscChk_append (a := 917504) 16384 4096 dkc14_3 dk14_4
theorem dkc14_5 : dscChk 917504 24576 = true :=
  dscChk_append (a := 917504) 20480 4096 dkc14_4 dk14_5
theorem dkc14_6 : dscChk 917504 28672 = true :=
  dscChk_append (a := 917504) 24576 4096 dkc14_5 dk14_6
theorem dkc14_7 : dscChk 917504 32768 = true :=
  dscChk_append (a := 917504) 28672 4096 dkc14_6 dk14_7
theorem dkc14_8 : dscChk 917504 36864 = true :=
  dscChk_append (a := 917504) 32768 4096 dkc14_7 dk14_8
theorem dkc14_9 : dscChk 917504 40960 = true :=
  dscChk_append (a := 917504) 36864 4096 dkc14_8 dk14_9
theorem dkc14_10 : dscChk 917504 45056 = true :=
  dscChk_append (a := 917504) 40960 4096 dkc14_9 dk14_10
theorem dkc14_11 : dscChk 917504 49152 = true :=
  dscChk_append (a := 917504) 45056 4096 dkc14_10 dk14_11
theorem dkc14_12 : dscChk 917504 53248 = true :=
  dscChk_append (a := 917504) 49152 4096 dkc14_11 dk14_12
theorem dkc14_13 : dscChk 917504 57344 = true :=
  dscChk_append (a := 917504) 53248 4096 dkc14_12 dk14_13
theorem dkc14_14 : dscChk 917504 61440 = true :=
  dscChk_append (a := 917504) 57344 4096 dkc14_13 dk14_14
theorem dkc14_15 : dscChk 917504 65536 = true :=
  dscChk_append (a := 917504) 61440 4096 dkc14_14 dk14_15

/-- Block 14 vollständig. -/
theorem dkBlock14 : dscChk 917504 65536 = true := dkc14_15

end Collatz
