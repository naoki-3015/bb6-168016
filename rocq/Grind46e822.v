Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 755). *)
Lemma NUM78X1402 : 216110648 = S 216110647.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
