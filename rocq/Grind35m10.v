Require Import Arith Lia.
Require Import Grind35h.
Lemma P67u2166 : 1 <= 71045853.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
