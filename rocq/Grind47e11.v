Require Import Arith Lia.

(* NUM79X factored numeral identities (chunk 19). *)
Lemma NUM79X6 : 2233776158024 = 2 * 1116888079009 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
