Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 48). *)
Lemma NUM70X21 : 590591972 = S 590591971.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
