Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 442). *)
Lemma NUM75X1333 : 82044261 = 82044263 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
