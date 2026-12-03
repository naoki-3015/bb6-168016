Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 627). *)
Lemma NUM78X1948 : 406977646 = 2 * 203488821 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
