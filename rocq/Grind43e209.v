Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 287). *)
Lemma NUM75X2363 : 282928010 = S 282928009.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
