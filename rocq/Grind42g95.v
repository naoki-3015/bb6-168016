(* ================================================================= *)
(* Phase 74: CASCADE74 segments CASCADE74ez. *)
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
               Grind42g94.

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

Lemma CASCADE74ez : forall w,
  hsteps (HB [312263; 176890; 19562; 2858; 1099; 568; 58; 5] 129237 1 3 (repeat (1, 2) 959867 ++ (1797839, 2) :: (1, 1) :: repeat (1, 2) 6555055 ++ (9720993, 2) :: (1, 1) :: repeat (1, 2) 41945311 ++ (85359543, 2) :: (1, 1) :: repeat (1, 2) 320447343 ++ (564155998, 2) :: (1, 1) :: repeat (1, 2) 2126128118 ++ (1026216150, 2) :: (1, 1) :: repeat (1, 2) 11736964962 ++ (122078095007, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1)
         (HB [312263; 176890; 19562; 2858; 1099; 568; 58; 5] 1089104 1 1919737 ((1797839, 2) :: (1, 1) :: repeat (1, 2) 6555055 ++ (9720993, 2) :: (1, 1) :: repeat (1, 2) 41945311 ++ (85359543, 2) :: (1, 1) :: repeat (1, 2) 320447343 ++ (564155998, 2) :: (1, 1) :: repeat (1, 2) 2126128118 ++ (1026216150, 2) :: (1, 1) :: repeat (1, 2) 11736964962 ++ (122078095007, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1).
Proof.
  intro w.
  replace 1089104 with (129237 + 959867)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 1919737 with (3 + 2 * 959867)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 4532: M pop12 (959867,) *)
  apply (pop12 959867 [312263; 176890; 19562; 2858; 1099; 568; 58; 5] 129237 3 ((1797839, 2) :: (1, 1) :: repeat (1, 2) 6555055 ++ (9720993, 2) :: (1, 1) :: repeat (1, 2) 41945311 ++ (85359543, 2) :: (1, 1) :: repeat (1, 2) 320447343 ++ (564155998, 2) :: (1, 1) :: repeat (1, 2) 2126128118 ++ (1026216150, 2) :: (1, 1) :: repeat (1, 2) 11736964962 ++ (122078095007, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1); closearith.
Qed.

(* CASCADE74fa: steps 4533-4538 of the CASCADE74 chain. *)
