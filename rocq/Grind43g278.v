(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75qj. *)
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
               Grind43s Grind43g277.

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

Lemma CASCADE75qj : forall w,
  hsteps (HB [69942; 5901; 3737; 532; 53; 0] 138222 1 273479 (repeat (1, 2) 3528710 ++ (33927584, 2) :: (1, 1) :: repeat (1, 2) 75969823 ++ (247732365, 2) :: (1, 1) :: repeat (1, 2) 4305717146 ++ (24093010478, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [69942; 5901; 3737; 532; 53; 0] 3666932 1 7330899 ((33927584, 2) :: (1, 1) :: repeat (1, 2) 75969823 ++ (247732365, 2) :: (1, 1) :: repeat (1, 2) 4305717146 ++ (24093010478, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  rewrite S75rqj1.
  rewrite S75rqj2.
  (* step 12602: M pop12 (3528710,) *)
  apply (pop12 3528710 [69942; 5901; 3737; 532; 53; 0] 138222 273479 ((33927584, 2) :: (1, 1) :: repeat (1, 2) 75969823 ++ (247732365, 2) :: (1, 1) :: repeat (1, 2) 4305717146 ++ (24093010478, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); exact S75rqj3.
Qed.

(* CASCADE75qk: steps 12603-12658 of the CASCADE75 chain. *)
