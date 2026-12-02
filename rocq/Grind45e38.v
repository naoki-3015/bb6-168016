Require Import Arith Lia.

(* NUM77X factored numeral identities (chunk 9). *)
Lemma NUM77X33 : 7765314020464 = 7765314020466 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
