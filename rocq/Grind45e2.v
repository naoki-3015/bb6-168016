Require Import Arith Lia.

(* NUM77X factored numeral identities (chunk 10). *)
Lemma NUM77X34 : 7765314020464 = 2 * 3882657010231 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
