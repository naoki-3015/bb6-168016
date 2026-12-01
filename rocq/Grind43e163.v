Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 245). *)
Lemma NUM75X2216 : 485291613 = 485291615 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
