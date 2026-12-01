Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 420). *)
Lemma NUM75X380 : 89086054 = 2 * 44543024 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
