(* ================================================================= *)
(* Phase 74: CASCADE74 segments CASCADE74q. *)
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
               Grind42s Grind42g7.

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

Lemma CASCADE74q : forall w,
  hsteps (HB [4591163; 2897313; 318675; 222691; 35425; 18560; 1121; 688; 83; 33; 19; 0] 1759159 1 3 (repeat (1, 2) 13880557 ++ (3926572, 2) :: (1, 1) :: repeat (1, 2) 245140838 ++ (2516681388, 2) :: (1, 1) :: repeat (1, 2) 5868482479 ++ (145552024933, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1)
         (HB [4591163; 2897313; 318675; 222691; 35425; 18560; 1121; 688; 83; 33; 19; 0] 15639716 1 27761117 ((3926572, 2) :: (1, 1) :: repeat (1, 2) 245140838 ++ (2516681388, 2) :: (1, 1) :: repeat (1, 2) 5868482479 ++ (145552024933, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1).
Proof.
  intro w.
  rewrite S74rq1.
  rewrite S74rq2.
  (* step 569: M pop12 (13880557,) *)
  apply (pop12 13880557 [4591163; 2897313; 318675; 222691; 35425; 18560; 1121; 688; 83; 33; 19; 0] 1759159 3 ((3926572, 2) :: (1, 1) :: repeat (1, 2) 245140838 ++ (2516681388, 2) :: (1, 1) :: repeat (1, 2) 5868482479 ++ (145552024933, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1); exact S74rq3.
Qed.

(* CASCADE74r: steps 570-576 of the CASCADE74 chain. *)
