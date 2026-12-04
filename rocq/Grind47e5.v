Require Import Arith Lia.

(* NUM79X factored numeral identities (chunk 13). *)
Lemma NUM79X11 : 22446208632778 = 2 * 11223104316387 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
