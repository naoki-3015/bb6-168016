(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75mw. *)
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
               Grind43s Grind43g216.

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

Lemma CASCADE75mw : forall w,
  hsteps (HB [1405427; 907495; 109013; 56710; 7374; 1207; 666; 40; 14; 5] 1744285 1 3 (repeat (1, 2) 6942182 ++ (13120264, 2) :: (1, 1) :: repeat (1, 2) 68924002 ++ (1641042389, 2) :: (1, 1) :: repeat (1, 2) 3645774046 ++ (4206580135, 2) :: (1, 1) :: repeat (1, 2) 24707493404 ++ (314358534628, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [1405427; 907495; 109013; 56710; 7374; 1207; 666; 40; 14; 5] 8686467 1 13884367 ((13120264, 2) :: (1, 1) :: repeat (1, 2) 68924002 ++ (1641042389, 2) :: (1, 1) :: repeat (1, 2) 3645774046 ++ (4206580135, 2) :: (1, 1) :: repeat (1, 2) 24707493404 ++ (314358534628, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  rewrite S75rmw1.
  rewrite S75rmw2.
  (* step 10360: M pop12 (6942182,) *)
  apply (pop12 6942182 [1405427; 907495; 109013; 56710; 7374; 1207; 666; 40; 14; 5] 1744285 3 ((13120264, 2) :: (1, 1) :: repeat (1, 2) 68924002 ++ (1641042389, 2) :: (1, 1) :: repeat (1, 2) 3645774046 ++ (4206580135, 2) :: (1, 1) :: repeat (1, 2) 24707493404 ++ (314358534628, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); exact S75rmw3.
Qed.

(* CASCADE75mx: steps 10361-10367 of the CASCADE75 chain. *)
