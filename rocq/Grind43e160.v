Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 242). *)
Lemma NUM75X2208 : 485291619 = S 485291618.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
