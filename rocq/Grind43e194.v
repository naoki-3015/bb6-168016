Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 273). *)
Lemma NUM75X510 : 328793015 = 2 * 20952158 + 286888699.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
