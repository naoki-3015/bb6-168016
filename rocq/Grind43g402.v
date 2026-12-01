(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75yd. *)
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
               Grind43s Grind43g401.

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

Lemma CASCADE75yd : forall w,
  hsteps (HB [1775501; 665763; 420911; 48259; 26097; 10405; 5572; 633; 103; 64; 5] 3474666 1 5516526 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 22793950 ++ (14631514, 2) :: (1, 1) :: repeat (1, 2) 141464003 ++ (202363611, 2) :: (1, 1) :: repeat (1, 2) 844361328 ++ (1323835572, 2) :: (1, 1) :: repeat (1, 2) 8859166660 ++ (6374677156, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [1775501; 665763; 420911; 48259; 26097; 10405; 5572; 633; 103; 64; 5] 3474667 1 5516528 ((1, 1) :: repeat (1, 2) 22793950 ++ (14631514, 2) :: (1, 1) :: repeat (1, 2) 141464003 ++ (202363611, 2) :: (1, 1) :: repeat (1, 2) 844361328 ++ (1323835572, 2) :: (1, 1) :: repeat (1, 2) 8859166660 ++ (6374677156, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  rewrite S75ryd1.
  rewrite S75ryd2.
  (* step 18344: M pop12 (1,) *)
  apply (pop12 1 [1775501; 665763; 420911; 48259; 26097; 10405; 5572; 633; 103; 64; 5] 3474666 5516526 ((1, 1) :: repeat (1, 2) 22793950 ++ (14631514, 2) :: (1, 1) :: repeat (1, 2) 141464003 ++ (202363611, 2) :: (1, 1) :: repeat (1, 2) 844361328 ++ (1323835572, 2) :: (1, 1) :: repeat (1, 2) 8859166660 ++ (6374677156, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); exact S75ryd3.
Qed.

(* CASCADE75ye: steps 18345-18345 of the CASCADE75 chain. *)
