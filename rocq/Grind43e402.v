Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 460). *)
Lemma NUM75X1065 : 69744178 = 69744180 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
