Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 288). *)
Lemma NUM75X2353 : 282928008 = 282928009 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
