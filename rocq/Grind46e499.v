Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 464). *)
Lemma NUM78X2529 : 1077653770 = 2 * 81771078 + 914111614.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
