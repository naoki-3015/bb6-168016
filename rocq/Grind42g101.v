(* ================================================================= *)
(* Phase 74: CASCADE74 segments CASCADE74ff. *)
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
               Grind42s Grind42g100.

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

Lemma CASCADE74ff : forall w,
  hsteps (HB [8474793; 1089104; 312263; 176890; 19562; 2858; 1099; 568; 58; 5] 14907950 1 9720992 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 41945311 ++ (85359543, 2) :: (1, 1) :: repeat (1, 2) 320447343 ++ (564155998, 2) :: (1, 1) :: repeat (1, 2) 2126128118 ++ (1026216150, 2) :: (1, 1) :: repeat (1, 2) 11736964962 ++ (122078095007, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1)
         (HB [8474793; 1089104; 312263; 176890; 19562; 2858; 1099; 568; 58; 5] 14907951 1 9720994 ((1, 1) :: repeat (1, 2) 41945311 ++ (85359543, 2) :: (1, 1) :: repeat (1, 2) 320447343 ++ (564155998, 2) :: (1, 1) :: repeat (1, 2) 2126128118 ++ (1026216150, 2) :: (1, 1) :: repeat (1, 2) 11736964962 ++ (122078095007, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1).
Proof.
  intro w.
  rewrite S74rff1.
  rewrite S74rff2.
  (* step 4548: M pop12 (1,) *)
  apply (pop12 1 [8474793; 1089104; 312263; 176890; 19562; 2858; 1099; 568; 58; 5] 14907950 9720992 ((1, 1) :: repeat (1, 2) 41945311 ++ (85359543, 2) :: (1, 1) :: repeat (1, 2) 320447343 ++ (564155998, 2) :: (1, 1) :: repeat (1, 2) 2126128118 ++ (1026216150, 2) :: (1, 1) :: repeat (1, 2) 11736964962 ++ (122078095007, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1); exact S74rff3.
Qed.

(* CASCADE74fg: steps 4549-4549 of the CASCADE74 chain. *)
