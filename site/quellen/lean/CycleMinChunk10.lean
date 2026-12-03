import Collatz.CycleMinDefs

/-! Satz 151, Block 10: Abstieg für alle Zahlen in `[655360, 720896)` (Kernel-Prüfung). -/

namespace Collatz

theorem dk10_0 : dscChk 655360 4096 = true := by decide +kernel
theorem dk10_1 : dscChk 659456 4096 = true := by decide +kernel
theorem dk10_2 : dscChk 663552 4096 = true := by decide +kernel
theorem dk10_3 : dscChk 667648 4096 = true := by decide +kernel
theorem dk10_4 : dscChk 671744 4096 = true := by decide +kernel
theorem dk10_5 : dscChk 675840 4096 = true := by decide +kernel
theorem dk10_6 : dscChk 679936 4096 = true := by decide +kernel
theorem dk10_7 : dscChk 684032 4096 = true := by decide +kernel
theorem dk10_8 : dscChk 688128 4096 = true := by decide +kernel
theorem dk10_9 : dscChk 692224 4096 = true := by decide +kernel
theorem dk10_10 : dscChk 696320 4096 = true := by decide +kernel
theorem dk10_11 : dscChk 700416 4096 = true := by decide +kernel
theorem dk10_12 : dscChk 704512 4096 = true := by decide +kernel
theorem dk10_13 : dscChk 708608 4096 = true := by decide +kernel
theorem dk10_14 : dscChk 712704 4096 = true := by decide +kernel
theorem dk10_15 : dscChk 716800 4096 = true := by decide +kernel

theorem dkc10_0 : dscChk 655360 4096 = true := dk10_0
theorem dkc10_1 : dscChk 655360 8192 = true :=
  dscChk_append (a := 655360) 4096 4096 dkc10_0 dk10_1
theorem dkc10_2 : dscChk 655360 12288 = true :=
  dscChk_append (a := 655360) 8192 4096 dkc10_1 dk10_2
theorem dkc10_3 : dscChk 655360 16384 = true :=
  dscChk_append (a := 655360) 12288 4096 dkc10_2 dk10_3
theorem dkc10_4 : dscChk 655360 20480 = true :=
  dscChk_append (a := 655360) 16384 4096 dkc10_3 dk10_4
theorem dkc10_5 : dscChk 655360 24576 = true :=
  dscChk_append (a := 655360) 20480 4096 dkc10_4 dk10_5
theorem dkc10_6 : dscChk 655360 28672 = true :=
  dscChk_append (a := 655360) 24576 4096 dkc10_5 dk10_6
theorem dkc10_7 : dscChk 655360 32768 = true :=
  dscChk_append (a := 655360) 28672 4096 dkc10_6 dk10_7
theorem dkc10_8 : dscChk 655360 36864 = true :=
  dscChk_append (a := 655360) 32768 4096 dkc10_7 dk10_8
theorem dkc10_9 : dscChk 655360 40960 = true :=
  dscChk_append (a := 655360) 36864 4096 dkc10_8 dk10_9
theorem dkc10_10 : dscChk 655360 45056 = true :=
  dscChk_append (a := 655360) 40960 4096 dkc10_9 dk10_10
theorem dkc10_11 : dscChk 655360 49152 = true :=
  dscChk_append (a := 655360) 45056 4096 dkc10_10 dk10_11
theorem dkc10_12 : dscChk 655360 53248 = true :=
  dscChk_append (a := 655360) 49152 4096 dkc10_11 dk10_12
theorem dkc10_13 : dscChk 655360 57344 = true :=
  dscChk_append (a := 655360) 53248 4096 dkc10_12 dk10_13
theorem dkc10_14 : dscChk 655360 61440 = true :=
  dscChk_append (a := 655360) 57344 4096 dkc10_13 dk10_14
theorem dkc10_15 : dscChk 655360 65536 = true :=
  dscChk_append (a := 655360) 61440 4096 dkc10_14 dk10_15

/-- Block 10 vollständig. -/
theorem dkBlock10 : dscChk 655360 65536 = true := dkc10_15

end Collatz
