Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 218). *)
Lemma NUM76X417 : 232435984 = 2 * 116217988 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
