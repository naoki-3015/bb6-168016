Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 339). *)
Lemma NUM75X9 : 143429393 = S 143429392.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
