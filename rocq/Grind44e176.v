Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 257). *)
Lemma NUM76X457 : 128472860 = S 128472859.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
