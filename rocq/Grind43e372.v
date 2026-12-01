Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 433). *)
Lemma NUM75X343 : 87470965 = 87470967 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
