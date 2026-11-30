Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 27). *)
Lemma NUM71X5 : 1181183950 = S 1181183949.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
