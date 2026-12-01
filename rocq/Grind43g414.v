(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75yp. *)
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
               Grind43s Grind43g413.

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

Lemma CASCADE75yp : forall w,
  hsteps (HB [17718333323; 10183002231; 1891086269; 1127289338; 156095516; 51104429; 26268618; 1775501; 665763; 420911; 48259; 26097; 10405; 5572; 633; 103; 64; 5] 6374677155 1 3 (repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [17718333323; 10183002231; 1891086269; 1127289338; 156095516; 51104429; 26268618; 1775501; 665763; 420911; 48259; 26097; 10405; 5572; 633; 103; 64; 5] 59996244101 1 107243133895 ((207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  rewrite S75ryp1.
  rewrite S75ryp2.
  (* step 18379: M pop12 (53621566946,) *)
  apply (pop12 53621566946 [17718333323; 10183002231; 1891086269; 1127289338; 156095516; 51104429; 26268618; 1775501; 665763; 420911; 48259; 26097; 10405; 5572; 633; 103; 64; 5] 6374677155 3 ((207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); exact S75ryp3.
Qed.

(* CASCADE75yq: steps 18380-18386 of the CASCADE75 chain. *)
