Require Import Arith Lia.

(* NUM73X factored numeral identities (chunk 13). *)
Lemma NUM73X11 : 314176153700 = 2 * 157088076848 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
