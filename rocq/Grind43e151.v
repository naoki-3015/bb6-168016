Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 234). *)
Lemma NUM75X1058 : 620152248 = 620152249 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
