Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 215). *)
Lemma NUM76X456 : 256674756 = 2 * 128337376 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
