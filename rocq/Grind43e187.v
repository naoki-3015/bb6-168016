Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 267). *)
Lemma NUM75X1396 : 329971546 = 329971547 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
