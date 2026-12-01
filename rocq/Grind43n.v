(* ================================================================= *)
(* Phase 75 (tail): the r29 = 4 closing (TOP75_4). *)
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
               Grind43a Grind43ab Grind43h.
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

Lemma TOP75_4 : forall beta, 2 <= beta ->
  hsteps (HB [1461530728775; 937880765119; 107243133895; 59996244101; 17718333323; 10183002231; 1891086269; 1127289338; 156095516; 51104429; 26268618; 1775501; 665763; 420911; 48259; 26097; 10405; 5572; 633; 103; 64; 5] 4577375063547 1 8516349784691
            ((4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [8516349784691; 4577375063547; 1461530728775; 937880765119; 107243133895; 59996244101; 17718333323; 10183002231; 1891086269; 1127289338; 156095516; 51104429; 26268618; 1775501; 665763; 420911; 48259; 26097; 10405; 5572; 633; 103; 64; 5]
            (beta + 2) 1 (2 * beta + 1) [] 1).
Proof.
  intros beta Hb.
  apply (hsteps_trans _ (HC [1461530728775; 937880765119; 107243133895; 59996244101; 17718333323; 10183002231; 1891086269; 1127289338; 156095516; 51104429; 26268618; 1775501; 665763; 420911; 48259; 26097; 10405; 5572; 633; 103; 64; 5]
    4577375063547 8516349784690 2
    ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM75h.
    apply (sTUP [1461530728775; 937880765119; 107243133895; 59996244101; 17718333323; 10183002231; 1891086269; 1127289338; 156095516; 51104429; 26268618; 1775501; 665763; 420911; 48259; 26097; 10405; 5572; 633; 103; 64; 5] 4577375063547 8516349784691
           4 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S75h0 | lia]. }
  apply (hsteps_trans _ (HB [1461530728775; 937880765119; 107243133895; 59996244101; 17718333323; 10183002231; 1891086269; 1127289338; 156095516; 51104429; 26268618; 1775501; 665763; 420911; 48259; 26097; 10405; 5572; 633; 103; 64; 5]
    4577375063546 1 8516349784690 ((2, 2) :: (2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM75a. rewrite NUM75b.
    apply (hGRIND_even 4258174892343 [1461530728775; 937880765119; 107243133895; 59996244101; 17718333323; 10183002231; 1891086269; 1127289338; 156095516; 51104429; 26268618; 1775501; 665763; 420911; 48259; 26097; 10405; 5572; 633; 103; 64; 5]
           4577375063546 ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S75g1 | exact S75g2]. }
  apply (hsteps_trans _ (HB [8516349784691; 4577375063547; 1461530728775; 937880765119; 107243133895; 59996244101; 17718333323; 10183002231; 1891086269; 1127289338; 156095516; 51104429; 26268618; 1775501; 665763; 420911; 48259; 26097; 10405; 5572; 633; 103; 64; 5] 3 1 3 (repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM75i'. rewrite NUM75j'. rewrite NUM75b.
    apply (hsteps_step _ (HB [S (S 8516349784689); S 4577375063546; 1461530728775; 937880765119; 107243133895; 59996244101; 17718333323; 10183002231; 1891086269; 1127289338; 156095516; 51104429; 26268618; 1775501; 665763; 420911; 48259; 26097; 10405; 5572; 633; 103; 64; 5] 3 1 3 (repeat (1, 2) (beta - 1)) 1));
      [apply hTRANS2_2; closearith | apply hsteps_refl]. }
  replace (beta + 2) with (3 + (beta - 1)) by lia.
  apply (CASCADE_POPFIN [8516349784691; 4577375063547; 1461530728775; 937880765119; 107243133895; 59996244101; 17718333323; 10183002231; 1891086269; 1127289338; 156095516; 51104429; 26268618; 1775501; 665763; 420911; 48259; 26097; 10405; 5572; 633; 103; 64; 5] 3 beta); lia.
Qed.

Print Assumptions TOP75_4.
