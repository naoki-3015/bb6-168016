(* ================================================================= *)
(* Phase 70: CASCADE70 segments CASCADE70cq. *)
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
               Grind38g51.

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

Lemma CASCADE70cq : forall w,
  hsteps (HB [43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 11753 1 3 (repeat (1, 2) 119697 ++ (431857, 2) :: (1, 1) :: repeat (1, 2) 1122052 ++ (1090356, 2) :: (1, 1) :: repeat (1, 2) 10002696 ++ (637178, 2) :: (1, 1) :: repeat (1, 2) 41981436 ++ (145219798, 2) :: (1, 1) :: repeat (1, 2) 590591974 ++ (53167454, 2) :: (1, 1) :: repeat (1, 2) 2999815991 ++ (4247519629, 2) :: (1, 1) :: repeat (1, 2) 20232815075 ++ (13738896933, 2) :: (1, 1) :: repeat (1, 2) 105259407756 ++ w) 1)
         (HB [43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 131450 1 239397 ((431857, 2) :: (1, 1) :: repeat (1, 2) 1122052 ++ (1090356, 2) :: (1, 1) :: repeat (1, 2) 10002696 ++ (637178, 2) :: (1, 1) :: repeat (1, 2) 41981436 ++ (145219798, 2) :: (1, 1) :: repeat (1, 2) 590591974 ++ (53167454, 2) :: (1, 1) :: repeat (1, 2) 2999815991 ++ (4247519629, 2) :: (1, 1) :: repeat (1, 2) 20232815075 ++ (13738896933, 2) :: (1, 1) :: repeat (1, 2) 105259407756 ++ w) 1).
Proof.
  intro w.
  replace 131450 with (11753 + 119697)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 239397 with (3 + 2 * 119697)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 3177: M pop12 (119697,) *)
  apply (pop12 119697 [43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 11753 3 ((431857, 2) :: (1, 1) :: repeat (1, 2) 1122052 ++ (1090356, 2) :: (1, 1) :: repeat (1, 2) 10002696 ++ (637178, 2) :: (1, 1) :: repeat (1, 2) 41981436 ++ (145219798, 2) :: (1, 1) :: repeat (1, 2) 590591974 ++ (53167454, 2) :: (1, 1) :: repeat (1, 2) 2999815991 ++ (4247519629, 2) :: (1, 1) :: repeat (1, 2) 20232815075 ++ (13738896933, 2) :: (1, 1) :: repeat (1, 2) 105259407756 ++ w) 1); closearith.
Qed.

(* CASCADE70cr: steps 3178-3183 of the CASCADE70 chain. *)
