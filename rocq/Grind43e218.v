Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 295). *)
Lemma NUM75X2014 : 260327112 = 2 * 32869356 + 194588400.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
