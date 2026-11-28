(* ================================================================= *)
(* Phase 65: CASCADE65 segments CASCADE65a. *)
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
               Grind33e1 Grind33e10 Grind33e11 Grind33e12 Grind33e13 Grind33e14 Grind33e9 Grind33m1 Grind33rep.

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

Lemma CASCADE65a : forall w,
  hsteps (HC [1714721272; 335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 0 3 2 (repeat (1, 2) 2439552172 ++ w) 1)
         (HB [9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 37351354 1 68161607 (repeat (1, 2) 335853941 ++ (1043013388, 2) :: (1, 1) :: repeat (1, 2) 2439552174 ++ w) 1).
Proof.
  intro w.
  (* step 1: P PX2A *)
  apply (hsteps_trans _ (HC [68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 335853940 1714721270 2 ((1, 1) :: repeat (1, 2) 2439552174 ++ w) 1)).
  {
    rewrite NUM65ta1. rewrite NUM65ta2. rewrite NUM65ta3.
    replace ((1, 1) :: repeat (1, 2) 2439552174 ++ w)
      with ((1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2439552172 ++ w)
      by (apply REP65a).
    exact (hsteps_step _ _ _ (hPX2A 1714721269 335853940 [68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] (repeat (1, 2) 2439552172 ++ w) 1) (hsteps_refl _)).
  }
  (* step 2: P PUSH *)
  apply (hsteps_trans _ (HC [68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 335853939 1 2 ((1714721268, 2) :: (1, 1) :: repeat (1, 2) 2439552174 ++ w) 1)).
  {
    rewrite NUM65X1.
    rewrite NUM65X2.
    apply (sPUSH [68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 335853939 1714721270 ((1, 1) :: repeat (1, 2) 2439552174 ++ w) 1); closearith.
  }
  (* step 3: P TDN *)
  apply (hsteps_trans _ (HB [68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 335853939 1 4 ((1714721268, 2) :: (1, 1) :: repeat (1, 2) 2439552174 ++ w) 1)).
  {
    apply (sTDN [68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 335853939 ((1714721268, 2) :: (1, 1) :: repeat (1, 2) 2439552174 ++ w) 1).
  }
  (* step 4: sTUP *)
  apply (hsteps_trans _ (HC [68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 335853939 3 2 ((1714721266, 2) :: (1, 1) :: repeat (1, 2) 2439552174 ++ w) 1)).
  {
    rewrite NUM65X3.
    apply (sTUP [68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 335853939 4 1714721268 2 ((1, 1) :: repeat (1, 2) 2439552174 ++ w) 1); closearith.
  }
  (* step 5: DIPGRIND 335853939 1043013388 *)
  apply (hsteps_trans _ (HC [68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 0 3 2 (repeat (1, 2) 335853939 ++ (1043013388, 2) :: (1, 1) :: repeat (1, 2) 2439552174 ++ w) 1)).
  {
    rewrite NUM65X4.
    apply (DIPGRIND 335853939 1043013388 [68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] ((1, 1) :: repeat (1, 2) 2439552174 ++ w) 1); closearith.
  }
  (* step 6: P PX2A *)
  apply (hsteps_trans _ (HC [9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 37351353 68161603 2 ((1, 1) :: repeat (1, 2) 335853941 ++ (1043013388, 2) :: (1, 1) :: repeat (1, 2) 2439552174 ++ w) 1)).
  {
    rewrite NUM65tb1. rewrite NUM65tb2. rewrite NUM65tb3.
    replace ((1, 1) :: repeat (1, 2) 335853941 ++ (1043013388, 2) :: (1, 1) :: repeat (1, 2) 2439552174 ++ w)
      with ((1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 335853939 ++ (1043013388, 2) :: (1, 1) :: repeat (1, 2) 2439552174 ++ w)
      by (apply REP65b).
    exact (hsteps_step _ _ _ (hPX2A 68161602 37351353 [9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] (repeat (1, 2) 335853939 ++ (1043013388, 2) :: (1, 1) :: repeat (1, 2) 2439552174 ++ w) 1) (hsteps_refl _)).
  }
  (* step 7: hGRIND 34080800 *)
  apply (hsteps_trans _ (HB [9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 37351353 1 68161606 ((1, 1) :: repeat (1, 2) 335853941 ++ (1043013388, 2) :: (1, 1) :: repeat (1, 2) 2439552174 ++ w) 1)).
  {
    rewrite NUM65X5.
    rewrite NUM65X6.
    apply (hGRIND 34080800 [9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 37351353 ((1, 1) :: repeat (1, 2) 335853941 ++ (1043013388, 2) :: (1, 1) :: repeat (1, 2) 2439552174 ++ w) 1); exact P65s7.
  }
  (* step 8: P POP *)
  rewrite NUM65X7.
  rewrite NUM65X8.
  apply (sPOP1 [9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 37351353 68161606 (repeat (1, 2) 335853941 ++ (1043013388, 2) :: (1, 1) :: repeat (1, 2) 2439552174 ++ w) 1); closearith.
Qed.

(* CASCADE65b: steps 9-9 of the CASCADE65 chain. *)
