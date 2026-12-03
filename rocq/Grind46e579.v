Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 536). *)
Lemma NUM78X863 : 732351920 = 2 * 27391278 + 677569364.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
