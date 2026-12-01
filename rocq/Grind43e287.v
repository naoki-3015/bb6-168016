Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 357). *)
Lemma NUM75X2204 : 141464003 = S 141464002.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
