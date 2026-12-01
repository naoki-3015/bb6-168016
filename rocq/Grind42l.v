(* ================================================================= *)
(* Phase 74 (tail): the TOP28 front (TOP74_TO_TOP28). *)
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
               Grind41a Grind41ab Grind41h
               Grind42a Grind42h Grind42j.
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

(* ----------------------------------------------------------------- *)
(* TOP74_TO_TOP28: the TOP27 state at (2j, 2) reaches TOP28 at     *)
(* the pair (2 * (j - 1808013721809), 2).  The front is the Phase 73   *)
(* front verbatim at the new constants: the first TUP rewrites     *)
(* via NUM73h (1808013721806 = 1808013721807 - 1, inherited from           *)
(* Grind40a.v), the hGRIND_even 904006860901 step rewrites the goal   *)
(* by NUM73a / NUM73b, and the TUP2_1 step rewrites via NUM73i' /  *)
(* NUM73b.  The two closed <= premises of the front steps are      *)
(* discharged by the leb lemmas S73h0 / S73g1 / S73g2 / S74a1,     *)
(* never by lia on the 180801M atoms.                                 *)
(* ----------------------------------------------------------------- *)

Lemma TOP74_TO_TOP28 : forall j beta, 1808013721810 <= j -> 2 <= beta ->
  hsteps (HB [314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 1270499756129 1 1808013721807
            ((2 * j, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [365382682191; 33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 2511496264362 1 4258174892343
            ((2 * (j - 1808013721809), 2) :: (1, 1)
             :: repeat (1, 2) (beta - 1)) 1).
Proof.
  intros j beta Hj Hb.
  assert (Hj4 : 4 <= j).
  { apply Nat.le_trans with 1808013721810; [closearith | exact Hj]. }
  assert (Hr : 1 <= j - 1808013721809).
  { assert (E : 1808013721809 = 1808013721810 - 1)
      by (exact S74f1).
    rewrite E. lia. }
  assert (Heq : 2 * j - 6 = 2 * 1808013721806 + 2 * (j - 1808013721809)).
  { assert (E1 : 1808013721809 = S (S (S 1808013721806)))
      by (exact S74f2).
    assert (E2 : 1808013721810 = S (S (S (S 1808013721806))))
      by (exact S74f3).
    rewrite E1. rewrite E2 in Hj. lia. }
  apply (hsteps_trans _ (HC [314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 1270499756129
    1808013721806 2 ((2 * j - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM73h.
    apply (sTUP [314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 1270499756129 1808013721807 (2 * j) 2
           ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S73h0 | lia]. }
  apply (hsteps_trans _ (HB [314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5]
    1270499756128 1 1808013721806 ((2, 2) :: (2 * j - 2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM73a. rewrite NUM73b.
    apply (hGRIND_even 904006860901 [314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5]
           1270499756128 ((2 * j - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1); [exact S73g1 | exact S73g2]. }
  apply (hsteps_trans _ (HC [1270499756129; 314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 1808013721806 1 2 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM73i'. rewrite NUM73b.
    assert (E : ((2 * j - 2 - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
              = ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP2_1 [314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 1270499756128
           1808013721805 (2 * j - 2) ((1, 1) :: repeat (1, 2) (beta - 1))
           1); lia. }
  apply (hsteps_trans _ (HB [1270499756129; 314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 1808013721806 1 4 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { apply (sTDN [1270499756129; 314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 1808013721806
           ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1). }
  apply (hsteps_trans _ (HC [1270499756129; 314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 1808013721806 3 2 ((2 * j - 6, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { assert (E : ((2 * j - 4 - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
              = ((2 * j - 6, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP [1270499756129; 314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 1808013721806
           4 (2 * j - 4) 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      lia. }
  apply (hsteps_trans _ (HC [1270499756129; 314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5]
    0 3 2 (repeat (1, 2) 1808013721806
     ++ ((2 * (j - 1808013721809), 2) :: (1, 1)
         :: repeat (1, 2) (beta - 1))) 1)).
  { rewrite Heq.
    apply (DIPGRIND 1808013721806 (2 * (j - 1808013721809))
           [1270499756129; 314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5]
           ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S74a1 | lia]. }
  apply (CASCADE74 ((2 * (j - 1808013721809), 2) :: (1, 1)
                    :: repeat (1, 2) (beta - 1))).
Qed.

Print Assumptions TOP74_TO_TOP28.
