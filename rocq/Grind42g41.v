(* ================================================================= *)
(* Phase 74: CASCADE74 segments CASCADE74bo. *)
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
               Grind42s Grind42g40.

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

Lemma CASCADE74bo : forall w,
  hsteps (HB [69446093; 21331481; 13587035; 2179317; 258475; 159855; 26507; 14415; 3405; 2026; 258; 93; 50; 14; 5] 111044478 1 82500694 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 490281680 ++ (1536118026, 2) :: (1, 1) :: repeat (1, 2) 5868482479 ++ (145552024933, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1)
         (HB [69446093; 21331481; 13587035; 2179317; 258475; 159855; 26507; 14415; 3405; 2026; 258; 93; 50; 14; 5] 111044479 1 82500696 ((1, 1) :: repeat (1, 2) 490281680 ++ (1536118026, 2) :: (1, 1) :: repeat (1, 2) 5868482479 ++ (145552024933, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1).
Proof.
  intro w.
  rewrite S74rbo1.
  rewrite S74rbo2.
  (* step 1849: M pop12 (1,) *)
  apply (pop12 1 [69446093; 21331481; 13587035; 2179317; 258475; 159855; 26507; 14415; 3405; 2026; 258; 93; 50; 14; 5] 111044478 82500694 ((1, 1) :: repeat (1, 2) 490281680 ++ (1536118026, 2) :: (1, 1) :: repeat (1, 2) 5868482479 ++ (145552024933, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1); exact S74rbo3.
Qed.

(* CASCADE74bp: steps 1850-1850 of the CASCADE74 chain. *)
