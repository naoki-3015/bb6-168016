Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1079). *)
Lemma NUM78X3351 : 46773532 = 46773534 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
