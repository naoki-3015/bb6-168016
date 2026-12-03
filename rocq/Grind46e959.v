Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 879). *)
Lemma NUM78X4651 : 103525466 = S 103525465.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
