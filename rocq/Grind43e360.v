Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 422). *)
Lemma NUM75X324 : 89086052 = 89086053 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
