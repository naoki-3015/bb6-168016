Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 487). *)
Lemma NUM75X2232 : 60219412 = 60219414 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
