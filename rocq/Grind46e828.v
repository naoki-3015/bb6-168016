Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 760). *)
Lemma NUM78X3522 : 213124186 = 2 * 106562091 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
