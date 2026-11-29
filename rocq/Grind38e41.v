Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 46). *)
Lemma NUM70X17 : 590591972 = 590591973 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
