Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 302). *)
Lemma NUM75X1751 : 205133012 = 205133013 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
