Require Import Arith Lia.

(* NUM68X factored numeral identities (chunk 48). *)
Lemma NUM68X148 : 192293197 = 192293199 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
