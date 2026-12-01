Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 512). *)
Lemma NUM75X2340 : 51104428 = 51104429 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
