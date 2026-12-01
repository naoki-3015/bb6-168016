Require Import Arith Lia.
Require Import Grind42h.
Lemma P74s4577 : 11736964961 <= 12763181110.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P74u4074 : 1 <= 20972653.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
