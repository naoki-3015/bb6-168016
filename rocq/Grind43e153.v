Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 236). *)
Lemma NUM75X1062 : 620152248 = S 620152247.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
