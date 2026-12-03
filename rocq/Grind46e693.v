Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 639). *)
Lemma NUM78X4461 : 362533756 = 2 * 181266876 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
