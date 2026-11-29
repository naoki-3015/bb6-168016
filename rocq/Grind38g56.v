(* ================================================================= *)
(* Phase 70: CASCADE70 segments CASCADE70cu. *)
(* ================================================================= *)

Require Import List Bool Arith Lia ZArith.
Import ListNotations.
Require Import TM Sections Mirror TokenPass Recoord Era Esc Dev
               Grind Grind2 Grind3 Grind4 Grind5 Grind6 Grind7 Grind8
               Grind9 Grind10 Grind11 Grind12 Grind13 Grind14 Grind15
               Grind16 Grind17 Grind18 Grind19 Grind20 Grind21 Grind22
               Grind23 Grind24 Grind25 Grind26 Grind26a Grind26b
               Grind26c Grind26d Grind26e Grind26f Grind26g Grind27a
               Grind27b Grind27c Grind27d Grind27e Grind27f Grind27g
               Grind38g55.

(* Section equality: componentwise, arithmetic leaves by lia.      *)
Ltac sec_eq :=
  repeat (first [ solve [reflexivity] | solve [lia] | f_equal ]).

(* Closed-numeral arithmetic: literals >= 7426 are parsed as       *)
(* Nat.of_num_uint atoms, which lia cannot relate to variables;    *)
(* for purely closed <= goals the boolean check decides them.      *)
Ltac closearith :=
  first [ lia
        | cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc];
          try (rewrite !Nat.tail_mul_spec); nia ].

Lemma CASCADE70cu : forall w,
  hsteps (HB [131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 239398 1 431859 (repeat (1, 2) 1122052 ++ (1090356, 2) :: (1, 1) :: repeat (1, 2) 10002696 ++ (637178, 2) :: (1, 1) :: repeat (1, 2) 41981436 ++ (145219798, 2) :: (1, 1) :: repeat (1, 2) 590591974 ++ (53167454, 2) :: (1, 1) :: repeat (1, 2) 2999815991 ++ (4247519629, 2) :: (1, 1) :: repeat (1, 2) 20232815075 ++ (13738896933, 2) :: (1, 1) :: repeat (1, 2) 105259407756 ++ w) 1)
         (HB [131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 1361450 1 2675963 ((1090356, 2) :: (1, 1) :: repeat (1, 2) 10002696 ++ (637178, 2) :: (1, 1) :: repeat (1, 2) 41981436 ++ (145219798, 2) :: (1, 1) :: repeat (1, 2) 590591974 ++ (53167454, 2) :: (1, 1) :: repeat (1, 2) 2999815991 ++ (4247519629, 2) :: (1, 1) :: repeat (1, 2) 20232815075 ++ (13738896933, 2) :: (1, 1) :: repeat (1, 2) 105259407756 ++ w) 1).
Proof.
  intro w.
  replace 1361450 with (239398 + 1122052)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 2675963 with (431859 + 2 * 1122052)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 3186: M pop12 (1122052,) *)
  apply (pop12 1122052 [131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 239398 431859 ((1090356, 2) :: (1, 1) :: repeat (1, 2) 10002696 ++ (637178, 2) :: (1, 1) :: repeat (1, 2) 41981436 ++ (145219798, 2) :: (1, 1) :: repeat (1, 2) 590591974 ++ (53167454, 2) :: (1, 1) :: repeat (1, 2) 2999815991 ++ (4247519629, 2) :: (1, 1) :: repeat (1, 2) 20232815075 ++ (13738896933, 2) :: (1, 1) :: repeat (1, 2) 105259407756 ++ w) 1); closearith.
Qed.

(* CASCADE70cv: steps 3187-3193 of the CASCADE70 chain. *)
