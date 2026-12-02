Require Import Arith Lia.

(* NUM77X factored numeral identities (chunk 6). *)
Lemma NUM77X35 : 7765314020468 = 2 * 3882657010231 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
